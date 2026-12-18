using System.Buffers.Binary;
namespace Cpp2CS.Judge.Execution;

internal sealed partial class NativeMachine
{
    private readonly List<(ulong Address, int Size)> pendingWrites = [];

    private sealed record PendingNew(ulong Address, int Size, TypeRef Type, string EventText, List<(ulong Address, byte Value)> InitialWrites,
        string? CctorEvent, List<(ulong Address, byte Value)>? CctorWrites);

    /// <summary>ObjectNew 已分配但尚未提交 new 事件的非异常堆对象，按分配顺序排列。</summary>
    private readonly List<PendingNew> pendingNews = [];

    /// <summary>Unicorn 的写钩子发生在写入前，value 只容纳 64 位；到块边界从内存读回全部字节，避免截断向量写入。</summary>
    private void FlushWrites()
    {
        foreach (var (address, size) in pendingWrites)
        {
            var bytes = new byte[size];
            platform.Read(address, bytes);
            CommitForWrite(address, bytes);
            side.Logged(address, bytes);
        }
        pendingWrites.Clear();
    }

    private void CommitPendingNew(PendingNew pending)
    {
        pendingNews.Remove(pending);
        side.CommitPending(pending.InitialWrites, pending.EventText, pending.CctorEvent, pending.CctorWrites);
    }

    private void CommitAllPendingNew()
    {
        if (pendingNews.Count == 0) return;
        var pending = pendingNews.ToArray();
        pendingNews.Clear();
        foreach (var item in pending) side.CommitPending(item.InitialWrites, item.EventText, item.CctorEvent, item.CctorWrites);
    }

    private static bool ContainsReference(ReadOnlySpan<byte> bytes, PendingNew pending)
    {
        for (var i = 0; i + 8 <= bytes.Length; i++)
        {
            var value = BinaryPrimitives.ReadUInt64LittleEndian(bytes.Slice(i, 8));
            if (value == pending.Address || (value > pending.Address && value < pending.Address + (ulong)pending.Size)) return true;
        }
        return false;
    }

    /// <summary>构造预分配的首次可观察使用：写入对象内存、地址写入可观察内存或作为调用实参。</summary>
    private void CommitForWrite(ulong address, ReadOnlySpan<byte> bytes)
    {
        if (pendingNews.Count == 0) return;
        foreach (var pending in pendingNews.ToArray())
        {
            var overlaps = address < pending.Address + (ulong)pending.Size && address + (ulong)bytes.Length > pending.Address;
            var observable = side.World.Observable(address) || side.World.Observable(address + (ulong)Math.Max(0, bytes.Length - 1));
            if (overlaps || observable && ContainsReference(bytes, pending)) CommitPendingNew(pending);
        }
    }

    internal static bool MatchesPendingRange(ulong value, ulong pendingAddress, int pendingSize) =>
        value == pendingAddress || (value > pendingAddress && value < pendingAddress + (ulong)pendingSize);

    private void CommitForCall(IReadOnlyList<byte[]> rawArguments, ulong[] observableArguments, ulong[]? indirectPointers = null)
    {
        if (pendingNews.Count == 0) return;
        foreach (var pending in pendingNews.ToArray())
        {
            var used = rawArguments.Any(bytes => ContainsReference(bytes, pending))
                || observableArguments.Any(value => MatchesPendingRange(value, pending.Address, pending.Size))
                || (indirectPointers is not null && indirectPointers.Any(value => MatchesPendingRange(value, pending.Address, pending.Size)));
            if (used) CommitPendingNew(pending);
        }
    }

    /// <summary>异常离开被测方法：抛出 L 时提交其构造预分配，其余未使用的预分配按 IL2CPP 放弃的未构造对象丢弃。</summary>
    private void OnThrowObject(ulong value)
    {
        foreach (var pending in pendingNews.ToArray())
            if (value == pending.Address || (value > pending.Address && value < pending.Address + (ulong)pending.Size))
                CommitPendingNew(pending);
        pendingNews.Clear();
    }

    private ulong GetPiece(NativeAbiPiece piece) => platform.GetRegisterPiece(piece);
    private void SetPiece(NativeAbiPiece piece, ulong value) => platform.SetRegisterPiece(piece, value);

    private ulong IndirectAddress(NativeAbiLocation location) =>
        location.StackOffset is { } slot ? side.Read64(platform.StackArgBase + (ulong)slot) : GetPiece(location.Pieces[0]);

    private byte[] ReadLocation(NativeAbiLocation location, ulong? indirectAddress = null)
    {
        if (location.Indirect)
        {
            var pointer = indirectAddress ?? IndirectAddress(location);
            var value = new byte[location.Shape.Size];
            side.Read(pointer, value);
            return value;
        }
        var bytes = new byte[location.Shape.Size];
        if (location.StackOffset is { } offset) side.Read(platform.StackArgBase + (ulong)offset, bytes);
        else foreach (var piece in location.Pieces)
            StructAbi.Bytes(GetPiece(piece), piece.Width / 8).CopyTo(bytes, piece.Offset);
        return bytes;
    }

    private void PutLocation(NativeAbiLocation location, byte[] bytes, bool pointer = false)
    {
        if (location.Indirect && !pointer) throw new InvalidOperationException("间接值需要显式副本地址");
        if (location.StackOffset is { } offset) platform.Write(platform.StackArgBase + (ulong)offset, bytes);
        else foreach (var piece in location.Pieces)
            SetPiece(piece, StructAbi.Bits(bytes.AsSpan(piece.Offset, piece.Width / 8)));
    }
}

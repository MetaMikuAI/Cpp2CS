namespace Cpp2CS.Judge.Execution;

internal sealed partial class NativeMachine
{
    private readonly List<(ulong Address, int Size)> pendingWrites = [];

    /// <summary>Unicorn 的写钩子发生在写入前，value 只容纳 64 位；到块边界从内存读回全部字节，避免截断向量写入。</summary>
    private void FlushWrites()
    {
        foreach (var (address, size) in pendingWrites)
        {
            var bytes = new byte[size];
            platform.Read(address, bytes);
            side.Logged(address, bytes);
        }
        pendingWrites.Clear();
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
